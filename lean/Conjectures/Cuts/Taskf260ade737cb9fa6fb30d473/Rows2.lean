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
noncomputable def rg1_v : R0 := by guard_target = (fun _ : ?v = ex1 1 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg1_eq : PLift (rg1_v = ex1 1) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg5_v : R0 := by guard_target = (fun _ : ?v = ex1 5 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg5_eq : PLift (rg5_v = ex1 5) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg9_v : R0 := by guard_target = (fun _ : ?v = ex1 9 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg9_eq : PLift (rg9_v = ex1 9) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg13_v : R0 := by guard_target = (fun _ : ?v = ex1 13 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg13_eq : PLift (rg13_v = ex1 13) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg17_v : R0 := by guard_target = (fun _ : ?v = ex1 17 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg17_eq : PLift (rg17_v = ex1 17) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg21_v : R0 := by guard_target = (fun _ : ?v = ex1 21 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg21_eq : PLift (rg21_v = ex1 21) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg25_v : R0 := by guard_target = (fun _ : ?v = ex1 25 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg25_eq : PLift (rg25_v = ex1 25) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg29_v : R0 := by guard_target = (fun _ : ?v = ex1 29 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg29_eq : PLift (rg29_v = ex1 29) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg33_v : R0 := by guard_target = (fun _ : ?v = ex1 33 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg33_eq : PLift (rg33_v = ex1 33) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg37_v : R0 := by guard_target = (fun _ : ?v = ex1 37 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg37_eq : PLift (rg37_v = ex1 37) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg41_v : R0 := by guard_target = (fun _ : ?v = ex1 41 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg41_eq : PLift (rg41_v = ex1 41) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg45_v : R0 := by guard_target = (fun _ : ?v = ex1 45 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg45_eq : PLift (rg45_v = ex1 45) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg49_v : R0 := by guard_target = (fun _ : ?v = ex1 49 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg49_eq : PLift (rg49_v = ex1 49) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg53_v : R0 := by guard_target = (fun _ : ?v = ex1 53 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg53_eq : PLift (rg53_v = ex1 53) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg57_v : R0 := by guard_target = (fun _ : ?v = ex1 57 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg57_eq : PLift (rg57_v = ex1 57) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg61_v : R0 := by guard_target = (fun _ : ?v = ex1 61 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg61_eq : PLift (rg61_v = ex1 61) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg65_v : R0 := by guard_target = (fun _ : ?v = ex1 65 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg65_eq : PLift (rg65_v = ex1 65) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg69_v : R0 := by guard_target = (fun _ : ?v = ex1 69 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg69_eq : PLift (rg69_v = ex1 69) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg73_v : R0 := by guard_target = (fun _ : ?v = ex1 73 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg73_eq : PLift (rg73_v = ex1 73) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg77_v : R0 := by guard_target = (fun _ : ?v = ex1 77 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg77_eq : PLift (rg77_v = ex1 77) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg81_v : R0 := by guard_target = (fun _ : ?v = ex1 81 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg81_eq : PLift (rg81_v = ex1 81) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg85_v : R0 := by guard_target = (fun _ : ?v = ex1 85 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg85_eq : PLift (rg85_v = ex1 85) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg89_v : R0 := by guard_target = (fun _ : ?v = ex1 89 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg89_eq : PLift (rg89_v = ex1 89) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg93_v : R0 := by guard_target = (fun _ : ?v = ex1 93 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg93_eq : PLift (rg93_v = ex1 93) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg97_v : R0 := by guard_target = (fun _ : ?v = ex1 97 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg97_eq : PLift (rg97_v = ex1 97) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg101_v : R0 := by guard_target = (fun _ : ?v = ex1 101 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg101_eq : PLift (rg101_v = ex1 101) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg105_v : R0 := by guard_target = (fun _ : ?v = ex1 105 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg105_eq : PLift (rg105_v = ex1 105) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg109_v : R0 := by guard_target = (fun _ : ?v = ex1 109 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg109_eq : PLift (rg109_v = ex1 109) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg113_v : R0 := by guard_target = (fun _ : ?v = ex1 113 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg113_eq : PLift (rg113_v = ex1 113) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg117_v : R0 := by guard_target = (fun _ : ?v = ex1 117 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg117_eq : PLift (rg117_v = ex1 117) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg121_v : R0 := by guard_target = (fun _ : ?v = ex1 121 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg121_eq : PLift (rg121_v = ex1 121) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg125_v : R0 := by guard_target = (fun _ : ?v = ex1 125 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg125_eq : PLift (rg125_v = ex1 125) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg129_v : R0 := by guard_target = (fun _ : ?v = ex1 129 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg129_eq : PLift (rg129_v = ex1 129) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg133_v : R0 := by guard_target = (fun _ : ?v = ex1 133 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg133_eq : PLift (rg133_v = ex1 133) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg137_v : R0 := by guard_target = (fun _ : ?v = ex1 137 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg137_eq : PLift (rg137_v = ex1 137) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg141_v : R0 := by guard_target = (fun _ : ?v = ex1 141 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg141_eq : PLift (rg141_v = ex1 141) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg145_v : R0 := by guard_target = (fun _ : ?v = ex1 145 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg145_eq : PLift (rg145_v = ex1 145) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg149_v : R0 := by guard_target = (fun _ : ?v = ex1 149 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg149_eq : PLift (rg149_v = ex1 149) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg153_v : R0 := by guard_target = (fun _ : ?v = ex1 153 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg153_eq : PLift (rg153_v = ex1 153) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg157_v : R0 := by guard_target = (fun _ : ?v = ex1 157 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg157_eq : PLift (rg157_v = ex1 157) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg161_v : R0 := by guard_target = (fun _ : ?v = ex1 161 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg161_eq : PLift (rg161_v = ex1 161) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg165_v : R0 := by guard_target = (fun _ : ?v = ex1 165 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg165_eq : PLift (rg165_v = ex1 165) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg169_v : R0 := by guard_target = (fun _ : ?v = ex1 169 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg169_eq : PLift (rg169_v = ex1 169) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg173_v : R0 := by guard_target = (fun _ : ?v = ex1 173 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg173_eq : PLift (rg173_v = ex1 173) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg177_v : R0 := by guard_target = (fun _ : ?v = ex1 177 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg177_eq : PLift (rg177_v = ex1 177) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg181_v : R0 := by guard_target = (fun _ : ?v = ex1 181 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg181_eq : PLift (rg181_v = ex1 181) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg185_v : R0 := by guard_target = (fun _ : ?v = ex1 185 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg185_eq : PLift (rg185_v = ex1 185) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg189_v : R0 := by guard_target = (fun _ : ?v = ex1 189 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg189_eq : PLift (rg189_v = ex1 189) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg193_v : R0 := by guard_target = (fun _ : ?v = ex1 193 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg193_eq : PLift (rg193_v = ex1 193) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg196_1_v : R0 := by guard_target = (fun _ : ?v = ex2 spH1 196 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg196_1_eq : PLift (rg196_1_v = ex2 spH1 196) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg198_1_v : R0 := by guard_target = (fun _ : ?v = ex2 spH1 198 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg198_1_eq : PLift (rg198_1_v = ex2 spH1 198) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg200_1_v : R0 := by guard_target = (fun _ : ?v = ex2 spH1 200 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg200_1_eq : PLift (rg200_1_v = ex2 spH1 200) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg202_1_v : R0 := by guard_target = (fun _ : ?v = ex2 spH1 202 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg202_1_eq : PLift (rg202_1_v = ex2 spH1 202) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg204_1_v : R0 := by guard_target = (fun _ : ?v = ex2 spH1 204 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg204_1_eq : PLift (rg204_1_v = ex2 spH1 204) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg206_1_v : R0 := by guard_target = (fun _ : ?v = ex2 spH1 206 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg206_1_eq : PLift (rg206_1_v = ex2 spH1 206) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg208_1_v : R0 := by guard_target = (fun _ : ?v = ex2 spH1 208 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg208_1_eq : PLift (rg208_1_v = ex2 spH1 208) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg210_1_v : R0 := by guard_target = (fun _ : ?v = ex2 spH1 210 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg210_1_eq : PLift (rg210_1_v = ex2 spH1 210) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg212_1_v : R0 := by guard_target = (fun _ : ?v = ex2 spH1 212 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg212_1_eq : PLift (rg212_1_v = ex2 spH1 212) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg214_1_v : R0 := by guard_target = (fun _ : ?v = ex2 spH1 214 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg214_1_eq : PLift (rg214_1_v = ex2 spH1 214) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg216_1_v : R0 := by guard_target = (fun _ : ?v = ex2 spH1 216 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg216_1_eq : PLift (rg216_1_v = ex2 spH1 216) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg218_1_v : R0 := by guard_target = (fun _ : ?v = ex2 spH1 218 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg218_1_eq : PLift (rg218_1_v = ex2 spH1 218) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg219_1_v : R0 := by guard_target = (fun _ : ?v = ex4 spH1 219 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg219_1_eq : PLift (rg219_1_v = ex4 spH1 219) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg221_1_v : R0 := by guard_target = (fun _ : ?v = ex4 spH1 221 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg221_1_eq : PLift (rg221_1_v = ex4 spH1 221) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg223_1_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ1 223 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg223_1_eq : PLift (rg223_1_v = ex4 spQ1 223) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg224_1_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ1 224 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg224_1_eq : PLift (rg224_1_v = ex4 spQ1 224) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg225_1_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ1 225 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg225_1_eq : PLift (rg225_1_v = ex4 spQ1 225) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg226_1_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ1 226 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg226_1_eq : PLift (rg226_1_v = ex4 spQ1 226) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg227_1_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ1 227 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg227_1_eq : PLift (rg227_1_v = ex4 spQ1 227) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg228_1_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ1 228 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg228_1_eq : PLift (rg228_1_v = ex4 spQ1 228) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg229_1_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ1 229 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg229_1_eq : PLift (rg229_1_v = ex4 spQ1 229) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg230_1_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ1 230 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg230_1_eq : PLift (rg230_1_v = ex4 spQ1 230) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg231_1_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ1 231 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg231_1_eq : PLift (rg231_1_v = ex4 spQ1 231) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg232_1_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ1 232 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg232_1_eq : PLift (rg232_1_v = ex4 spQ1 232) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg233_1_v : R0 := by guard_target = (fun _ : ?v = ex4 spQ1 233 => R0) (by reduce; rfl); exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg233_1_eq : PLift (rg233_1_v = ex4 spQ1 233) := ⟨by decide +kernel⟩

end
end F260Rows
end F260
