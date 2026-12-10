import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Task8a134f5e610b68feac708f69.OddComposite.CompBase

/- Adapted from Conjectures.Cuts.Taska524b481c147274b52d61807.Rows1 at b186280b594b8ecd8cf3f6fef9c0bc8f083f3490, Apache-2.0. Relocated module and names. -/

noncomputable section

namespace EvenEightA524
namespace EvenEightA524Rows
noncomputable section
open HistSieve RowSieve PackedWord Comp CompSlice

noncomputable def eqListNat : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a b && eqListNat as bs
  | _, _ => false
noncomputable def eqRow : List (List Nat) → List (List Nat) → Bool
  | [], [] => true
  | a :: as, b :: bs => eqListNat a b && eqRow as bs
  | _, _ => false
noncomputable def eqOptRow : Option (List (List Nat)) → Option (List (List Nat)) → Bool
  | none, none => true
  | some a, some b => eqRow a b
  | _, _ => false

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg0_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 0 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg1_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 1 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg2_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 2 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg3_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 3 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg4_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 4 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg5_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 5 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg6_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 6 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg7_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 7 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg8_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 8 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg9_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 9 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg10_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 10 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg11_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 11 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg12_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 12 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg13_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 13 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg14_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 14 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg15_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 15 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg16_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 16 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg17_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 17 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg18_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 18 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg19_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 19 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg20_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 20 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg21_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 21 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg22_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 22 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg23_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 23 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg24_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 24 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg25_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 25 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg26_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 26 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg27_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 27 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg28_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 28 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg29_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 29 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg30_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 30 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg31_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 31 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg32_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 32 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg33_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 33 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg34_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 34 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg35_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 35 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg36_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 36 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg37_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 37 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg38_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 38 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg39_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 39 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg40_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 40 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg41_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 41 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg42_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 42 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg43_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 43 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg44_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 44 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg45_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 45 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg46_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 46 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg47_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 47 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg48_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 48 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg49_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 49 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg50_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 50 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg51_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 51 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg52_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 52 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg53_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 53 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg54_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 54 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg55_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 55 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg56_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 56 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg57_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 57 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg58_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 58 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg59_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 59 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg60_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 60 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg61_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 61 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg62_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 62 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg63_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 63 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg64_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 64 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg65_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 65 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg66_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 66 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg67_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 67 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg68_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 68 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg69_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 69 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg70_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 70 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg71_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 71 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg72_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 72 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg73_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 73 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg74_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 74 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg75_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 75 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg76_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 76 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg77_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 77 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg78_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 78 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg79_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 79 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg80_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 80 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg81_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 81 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg82_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 82 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg83_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 83 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg84_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 84 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg85_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 85 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg86_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 86 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg87_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 87 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg88_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 88 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg89_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 89 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg90_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 90 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg91_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 91 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg92_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 92 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg93_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 93 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg94_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 94 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg95_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 95 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg96_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 96 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg97_v : Option (List (List Nat)) := by
  guard_target = (fun _ : ?v = extractOneRowF (mkRowMasks 1) allSpecs11 97 => Option (List (List Nat))) (by reduce; rfl)
  exact ?v

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem rgB0_0 :
    ((((((rg0_v = extractOneRowF (mkRowMasks 1) allSpecs11 0) ∧ ((rg1_v = extractOneRowF (mkRowMasks 1) allSpecs11 1) ∧ (rg2_v = extractOneRowF (mkRowMasks 1) allSpecs11 2))) ∧ ((rg3_v = extractOneRowF (mkRowMasks 1) allSpecs11 3) ∧ ((rg4_v = extractOneRowF (mkRowMasks 1) allSpecs11 4) ∧ (rg5_v = extractOneRowF (mkRowMasks 1) allSpecs11 5)))) ∧ (((rg6_v = extractOneRowF (mkRowMasks 1) allSpecs11 6) ∧ ((rg7_v = extractOneRowF (mkRowMasks 1) allSpecs11 7) ∧ (rg8_v = extractOneRowF (mkRowMasks 1) allSpecs11 8))) ∧ ((rg9_v = extractOneRowF (mkRowMasks 1) allSpecs11 9) ∧ ((rg10_v = extractOneRowF (mkRowMasks 1) allSpecs11 10) ∧ (rg11_v = extractOneRowF (mkRowMasks 1) allSpecs11 11))))) ∧ ((((rg12_v = extractOneRowF (mkRowMasks 1) allSpecs11 12) ∧ ((rg13_v = extractOneRowF (mkRowMasks 1) allSpecs11 13) ∧ (rg14_v = extractOneRowF (mkRowMasks 1) allSpecs11 14))) ∧ ((rg15_v = extractOneRowF (mkRowMasks 1) allSpecs11 15) ∧ ((rg16_v = extractOneRowF (mkRowMasks 1) allSpecs11 16) ∧ (rg17_v = extractOneRowF (mkRowMasks 1) allSpecs11 17)))) ∧ (((rg18_v = extractOneRowF (mkRowMasks 1) allSpecs11 18) ∧ ((rg19_v = extractOneRowF (mkRowMasks 1) allSpecs11 19) ∧ (rg20_v = extractOneRowF (mkRowMasks 1) allSpecs11 20))) ∧ ((rg21_v = extractOneRowF (mkRowMasks 1) allSpecs11 21) ∧ ((rg22_v = extractOneRowF (mkRowMasks 1) allSpecs11 22) ∧ (rg23_v = extractOneRowF (mkRowMasks 1) allSpecs11 23)))))) ∧ (((((rg24_v = extractOneRowF (mkRowMasks 1) allSpecs11 24) ∧ ((rg25_v = extractOneRowF (mkRowMasks 1) allSpecs11 25) ∧ (rg26_v = extractOneRowF (mkRowMasks 1) allSpecs11 26))) ∧ ((rg27_v = extractOneRowF (mkRowMasks 1) allSpecs11 27) ∧ ((rg28_v = extractOneRowF (mkRowMasks 1) allSpecs11 28) ∧ (rg29_v = extractOneRowF (mkRowMasks 1) allSpecs11 29)))) ∧ (((rg30_v = extractOneRowF (mkRowMasks 1) allSpecs11 30) ∧ ((rg31_v = extractOneRowF (mkRowMasks 1) allSpecs11 31) ∧ (rg32_v = extractOneRowF (mkRowMasks 1) allSpecs11 32))) ∧ ((rg33_v = extractOneRowF (mkRowMasks 1) allSpecs11 33) ∧ ((rg34_v = extractOneRowF (mkRowMasks 1) allSpecs11 34) ∧ (rg35_v = extractOneRowF (mkRowMasks 1) allSpecs11 35))))) ∧ ((((rg36_v = extractOneRowF (mkRowMasks 1) allSpecs11 36) ∧ ((rg37_v = extractOneRowF (mkRowMasks 1) allSpecs11 37) ∧ (rg38_v = extractOneRowF (mkRowMasks 1) allSpecs11 38))) ∧ ((rg39_v = extractOneRowF (mkRowMasks 1) allSpecs11 39) ∧ ((rg40_v = extractOneRowF (mkRowMasks 1) allSpecs11 40) ∧ (rg41_v = extractOneRowF (mkRowMasks 1) allSpecs11 41)))) ∧ (((rg42_v = extractOneRowF (mkRowMasks 1) allSpecs11 42) ∧ ((rg43_v = extractOneRowF (mkRowMasks 1) allSpecs11 43) ∧ (rg44_v = extractOneRowF (mkRowMasks 1) allSpecs11 44))) ∧ (((rg45_v = extractOneRowF (mkRowMasks 1) allSpecs11 45) ∧ (rg46_v = extractOneRowF (mkRowMasks 1) allSpecs11 46)) ∧ ((rg47_v = extractOneRowF (mkRowMasks 1) allSpecs11 47) ∧ (rg48_v = extractOneRowF (mkRowMasks 1) allSpecs11 48))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro (by decide +kernel) (And.intro (by decide +kernel) (by decide +kernel))) (And.intro (by decide +kernel) (And.intro (by decide +kernel) (by decide +kernel)))) (And.intro (And.intro (by decide +kernel) (And.intro (by decide +kernel) (by decide +kernel))) (And.intro (by decide +kernel) (And.intro (by decide +kernel) (by decide +kernel))))) (And.intro (And.intro (And.intro (by decide +kernel) (And.intro (by decide +kernel) (by decide +kernel))) (And.intro (by decide +kernel) (And.intro (by decide +kernel) (by decide +kernel)))) (And.intro (And.intro (by decide +kernel) (And.intro (by decide +kernel) (by decide +kernel))) (And.intro (by decide +kernel) (And.intro (by decide +kernel) (by decide +kernel)))))) (And.intro (And.intro (And.intro (And.intro (by decide +kernel) (And.intro (by decide +kernel) (by decide +kernel))) (And.intro (by decide +kernel) (And.intro (by decide +kernel) (by decide +kernel)))) (And.intro (And.intro (by decide +kernel) (And.intro (by decide +kernel) (by decide +kernel))) (And.intro (by decide +kernel) (And.intro (by decide +kernel) (by decide +kernel))))) (And.intro (And.intro (And.intro (by decide +kernel) (And.intro (by decide +kernel) (by decide +kernel))) (And.intro (by decide +kernel) (And.intro (by decide +kernel) (by decide +kernel)))) (And.intro (And.intro (by decide +kernel) (And.intro (by decide +kernel) (by decide +kernel))) (And.intro (And.intro (by decide +kernel) (by decide +kernel)) (And.intro (by decide +kernel) (by decide +kernel)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem rgB0_1 :
    ((((((rg49_v = extractOneRowF (mkRowMasks 1) allSpecs11 49) ∧ ((rg50_v = extractOneRowF (mkRowMasks 1) allSpecs11 50) ∧ (rg51_v = extractOneRowF (mkRowMasks 1) allSpecs11 51))) ∧ ((rg52_v = extractOneRowF (mkRowMasks 1) allSpecs11 52) ∧ ((rg53_v = extractOneRowF (mkRowMasks 1) allSpecs11 53) ∧ (rg54_v = extractOneRowF (mkRowMasks 1) allSpecs11 54)))) ∧ (((rg55_v = extractOneRowF (mkRowMasks 1) allSpecs11 55) ∧ ((rg56_v = extractOneRowF (mkRowMasks 1) allSpecs11 56) ∧ (rg57_v = extractOneRowF (mkRowMasks 1) allSpecs11 57))) ∧ ((rg58_v = extractOneRowF (mkRowMasks 1) allSpecs11 58) ∧ ((rg59_v = extractOneRowF (mkRowMasks 1) allSpecs11 59) ∧ (rg60_v = extractOneRowF (mkRowMasks 1) allSpecs11 60))))) ∧ ((((rg61_v = extractOneRowF (mkRowMasks 1) allSpecs11 61) ∧ ((rg62_v = extractOneRowF (mkRowMasks 1) allSpecs11 62) ∧ (rg63_v = extractOneRowF (mkRowMasks 1) allSpecs11 63))) ∧ ((rg64_v = extractOneRowF (mkRowMasks 1) allSpecs11 64) ∧ ((rg65_v = extractOneRowF (mkRowMasks 1) allSpecs11 65) ∧ (rg66_v = extractOneRowF (mkRowMasks 1) allSpecs11 66)))) ∧ (((rg67_v = extractOneRowF (mkRowMasks 1) allSpecs11 67) ∧ ((rg68_v = extractOneRowF (mkRowMasks 1) allSpecs11 68) ∧ (rg69_v = extractOneRowF (mkRowMasks 1) allSpecs11 69))) ∧ ((rg70_v = extractOneRowF (mkRowMasks 1) allSpecs11 70) ∧ ((rg71_v = extractOneRowF (mkRowMasks 1) allSpecs11 71) ∧ (rg72_v = extractOneRowF (mkRowMasks 1) allSpecs11 72)))))) ∧ (((((rg73_v = extractOneRowF (mkRowMasks 1) allSpecs11 73) ∧ ((rg74_v = extractOneRowF (mkRowMasks 1) allSpecs11 74) ∧ (rg75_v = extractOneRowF (mkRowMasks 1) allSpecs11 75))) ∧ ((rg76_v = extractOneRowF (mkRowMasks 1) allSpecs11 76) ∧ ((rg77_v = extractOneRowF (mkRowMasks 1) allSpecs11 77) ∧ (rg78_v = extractOneRowF (mkRowMasks 1) allSpecs11 78)))) ∧ (((rg79_v = extractOneRowF (mkRowMasks 1) allSpecs11 79) ∧ ((rg80_v = extractOneRowF (mkRowMasks 1) allSpecs11 80) ∧ (rg81_v = extractOneRowF (mkRowMasks 1) allSpecs11 81))) ∧ ((rg82_v = extractOneRowF (mkRowMasks 1) allSpecs11 82) ∧ ((rg83_v = extractOneRowF (mkRowMasks 1) allSpecs11 83) ∧ (rg84_v = extractOneRowF (mkRowMasks 1) allSpecs11 84))))) ∧ ((((rg85_v = extractOneRowF (mkRowMasks 1) allSpecs11 85) ∧ ((rg86_v = extractOneRowF (mkRowMasks 1) allSpecs11 86) ∧ (rg87_v = extractOneRowF (mkRowMasks 1) allSpecs11 87))) ∧ ((rg88_v = extractOneRowF (mkRowMasks 1) allSpecs11 88) ∧ ((rg89_v = extractOneRowF (mkRowMasks 1) allSpecs11 89) ∧ (rg90_v = extractOneRowF (mkRowMasks 1) allSpecs11 90)))) ∧ (((rg91_v = extractOneRowF (mkRowMasks 1) allSpecs11 91) ∧ ((rg92_v = extractOneRowF (mkRowMasks 1) allSpecs11 92) ∧ (rg93_v = extractOneRowF (mkRowMasks 1) allSpecs11 93))) ∧ (((rg94_v = extractOneRowF (mkRowMasks 1) allSpecs11 94) ∧ (rg95_v = extractOneRowF (mkRowMasks 1) allSpecs11 95)) ∧ ((rg96_v = extractOneRowF (mkRowMasks 1) allSpecs11 96) ∧ (rg97_v = extractOneRowF (mkRowMasks 1) allSpecs11 97))))))) :=
  (And.intro (And.intro (And.intro (And.intro (And.intro (by decide +kernel) (And.intro (by decide +kernel) (by decide +kernel))) (And.intro (by decide +kernel) (And.intro (by decide +kernel) (by decide +kernel)))) (And.intro (And.intro (by decide +kernel) (And.intro (by decide +kernel) (by decide +kernel))) (And.intro (by decide +kernel) (And.intro (by decide +kernel) (by decide +kernel))))) (And.intro (And.intro (And.intro (by decide +kernel) (And.intro (by decide +kernel) (by decide +kernel))) (And.intro (by decide +kernel) (And.intro (by decide +kernel) (by decide +kernel)))) (And.intro (And.intro (by decide +kernel) (And.intro (by decide +kernel) (by decide +kernel))) (And.intro (by decide +kernel) (And.intro (by decide +kernel) (by decide +kernel)))))) (And.intro (And.intro (And.intro (And.intro (by decide +kernel) (And.intro (by decide +kernel) (by decide +kernel))) (And.intro (by decide +kernel) (And.intro (by decide +kernel) (by decide +kernel)))) (And.intro (And.intro (by decide +kernel) (And.intro (by decide +kernel) (by decide +kernel))) (And.intro (by decide +kernel) (And.intro (by decide +kernel) (by decide +kernel))))) (And.intro (And.intro (And.intro (by decide +kernel) (And.intro (by decide +kernel) (by decide +kernel))) (And.intro (by decide +kernel) (And.intro (by decide +kernel) (by decide +kernel)))) (And.intro (And.intro (by decide +kernel) (And.intro (by decide +kernel) (by decide +kernel))) (And.intro (And.intro (by decide +kernel) (by decide +kernel)) (And.intro (by decide +kernel) (by decide +kernel)))))))

theorem rgB0 :
    ((((((rg0_v = extractOneRowF (mkRowMasks 1) allSpecs11 0) ∧ ((rg1_v = extractOneRowF (mkRowMasks 1) allSpecs11 1) ∧ (rg2_v = extractOneRowF (mkRowMasks 1) allSpecs11 2))) ∧ ((rg3_v = extractOneRowF (mkRowMasks 1) allSpecs11 3) ∧ ((rg4_v = extractOneRowF (mkRowMasks 1) allSpecs11 4) ∧ (rg5_v = extractOneRowF (mkRowMasks 1) allSpecs11 5)))) ∧ (((rg6_v = extractOneRowF (mkRowMasks 1) allSpecs11 6) ∧ ((rg7_v = extractOneRowF (mkRowMasks 1) allSpecs11 7) ∧ (rg8_v = extractOneRowF (mkRowMasks 1) allSpecs11 8))) ∧ ((rg9_v = extractOneRowF (mkRowMasks 1) allSpecs11 9) ∧ ((rg10_v = extractOneRowF (mkRowMasks 1) allSpecs11 10) ∧ (rg11_v = extractOneRowF (mkRowMasks 1) allSpecs11 11))))) ∧ ((((rg12_v = extractOneRowF (mkRowMasks 1) allSpecs11 12) ∧ ((rg13_v = extractOneRowF (mkRowMasks 1) allSpecs11 13) ∧ (rg14_v = extractOneRowF (mkRowMasks 1) allSpecs11 14))) ∧ ((rg15_v = extractOneRowF (mkRowMasks 1) allSpecs11 15) ∧ ((rg16_v = extractOneRowF (mkRowMasks 1) allSpecs11 16) ∧ (rg17_v = extractOneRowF (mkRowMasks 1) allSpecs11 17)))) ∧ (((rg18_v = extractOneRowF (mkRowMasks 1) allSpecs11 18) ∧ ((rg19_v = extractOneRowF (mkRowMasks 1) allSpecs11 19) ∧ (rg20_v = extractOneRowF (mkRowMasks 1) allSpecs11 20))) ∧ ((rg21_v = extractOneRowF (mkRowMasks 1) allSpecs11 21) ∧ ((rg22_v = extractOneRowF (mkRowMasks 1) allSpecs11 22) ∧ (rg23_v = extractOneRowF (mkRowMasks 1) allSpecs11 23)))))) ∧ (((((rg24_v = extractOneRowF (mkRowMasks 1) allSpecs11 24) ∧ ((rg25_v = extractOneRowF (mkRowMasks 1) allSpecs11 25) ∧ (rg26_v = extractOneRowF (mkRowMasks 1) allSpecs11 26))) ∧ ((rg27_v = extractOneRowF (mkRowMasks 1) allSpecs11 27) ∧ ((rg28_v = extractOneRowF (mkRowMasks 1) allSpecs11 28) ∧ (rg29_v = extractOneRowF (mkRowMasks 1) allSpecs11 29)))) ∧ (((rg30_v = extractOneRowF (mkRowMasks 1) allSpecs11 30) ∧ ((rg31_v = extractOneRowF (mkRowMasks 1) allSpecs11 31) ∧ (rg32_v = extractOneRowF (mkRowMasks 1) allSpecs11 32))) ∧ ((rg33_v = extractOneRowF (mkRowMasks 1) allSpecs11 33) ∧ ((rg34_v = extractOneRowF (mkRowMasks 1) allSpecs11 34) ∧ (rg35_v = extractOneRowF (mkRowMasks 1) allSpecs11 35))))) ∧ ((((rg36_v = extractOneRowF (mkRowMasks 1) allSpecs11 36) ∧ ((rg37_v = extractOneRowF (mkRowMasks 1) allSpecs11 37) ∧ (rg38_v = extractOneRowF (mkRowMasks 1) allSpecs11 38))) ∧ ((rg39_v = extractOneRowF (mkRowMasks 1) allSpecs11 39) ∧ ((rg40_v = extractOneRowF (mkRowMasks 1) allSpecs11 40) ∧ (rg41_v = extractOneRowF (mkRowMasks 1) allSpecs11 41)))) ∧ (((rg42_v = extractOneRowF (mkRowMasks 1) allSpecs11 42) ∧ ((rg43_v = extractOneRowF (mkRowMasks 1) allSpecs11 43) ∧ (rg44_v = extractOneRowF (mkRowMasks 1) allSpecs11 44))) ∧ (((rg45_v = extractOneRowF (mkRowMasks 1) allSpecs11 45) ∧ (rg46_v = extractOneRowF (mkRowMasks 1) allSpecs11 46)) ∧ ((rg47_v = extractOneRowF (mkRowMasks 1) allSpecs11 47) ∧ (rg48_v = extractOneRowF (mkRowMasks 1) allSpecs11 48))))))) ∧ ((((((rg49_v = extractOneRowF (mkRowMasks 1) allSpecs11 49) ∧ ((rg50_v = extractOneRowF (mkRowMasks 1) allSpecs11 50) ∧ (rg51_v = extractOneRowF (mkRowMasks 1) allSpecs11 51))) ∧ ((rg52_v = extractOneRowF (mkRowMasks 1) allSpecs11 52) ∧ ((rg53_v = extractOneRowF (mkRowMasks 1) allSpecs11 53) ∧ (rg54_v = extractOneRowF (mkRowMasks 1) allSpecs11 54)))) ∧ (((rg55_v = extractOneRowF (mkRowMasks 1) allSpecs11 55) ∧ ((rg56_v = extractOneRowF (mkRowMasks 1) allSpecs11 56) ∧ (rg57_v = extractOneRowF (mkRowMasks 1) allSpecs11 57))) ∧ ((rg58_v = extractOneRowF (mkRowMasks 1) allSpecs11 58) ∧ ((rg59_v = extractOneRowF (mkRowMasks 1) allSpecs11 59) ∧ (rg60_v = extractOneRowF (mkRowMasks 1) allSpecs11 60))))) ∧ ((((rg61_v = extractOneRowF (mkRowMasks 1) allSpecs11 61) ∧ ((rg62_v = extractOneRowF (mkRowMasks 1) allSpecs11 62) ∧ (rg63_v = extractOneRowF (mkRowMasks 1) allSpecs11 63))) ∧ ((rg64_v = extractOneRowF (mkRowMasks 1) allSpecs11 64) ∧ ((rg65_v = extractOneRowF (mkRowMasks 1) allSpecs11 65) ∧ (rg66_v = extractOneRowF (mkRowMasks 1) allSpecs11 66)))) ∧ (((rg67_v = extractOneRowF (mkRowMasks 1) allSpecs11 67) ∧ ((rg68_v = extractOneRowF (mkRowMasks 1) allSpecs11 68) ∧ (rg69_v = extractOneRowF (mkRowMasks 1) allSpecs11 69))) ∧ ((rg70_v = extractOneRowF (mkRowMasks 1) allSpecs11 70) ∧ ((rg71_v = extractOneRowF (mkRowMasks 1) allSpecs11 71) ∧ (rg72_v = extractOneRowF (mkRowMasks 1) allSpecs11 72)))))) ∧ (((((rg73_v = extractOneRowF (mkRowMasks 1) allSpecs11 73) ∧ ((rg74_v = extractOneRowF (mkRowMasks 1) allSpecs11 74) ∧ (rg75_v = extractOneRowF (mkRowMasks 1) allSpecs11 75))) ∧ ((rg76_v = extractOneRowF (mkRowMasks 1) allSpecs11 76) ∧ ((rg77_v = extractOneRowF (mkRowMasks 1) allSpecs11 77) ∧ (rg78_v = extractOneRowF (mkRowMasks 1) allSpecs11 78)))) ∧ (((rg79_v = extractOneRowF (mkRowMasks 1) allSpecs11 79) ∧ ((rg80_v = extractOneRowF (mkRowMasks 1) allSpecs11 80) ∧ (rg81_v = extractOneRowF (mkRowMasks 1) allSpecs11 81))) ∧ ((rg82_v = extractOneRowF (mkRowMasks 1) allSpecs11 82) ∧ ((rg83_v = extractOneRowF (mkRowMasks 1) allSpecs11 83) ∧ (rg84_v = extractOneRowF (mkRowMasks 1) allSpecs11 84))))) ∧ ((((rg85_v = extractOneRowF (mkRowMasks 1) allSpecs11 85) ∧ ((rg86_v = extractOneRowF (mkRowMasks 1) allSpecs11 86) ∧ (rg87_v = extractOneRowF (mkRowMasks 1) allSpecs11 87))) ∧ ((rg88_v = extractOneRowF (mkRowMasks 1) allSpecs11 88) ∧ ((rg89_v = extractOneRowF (mkRowMasks 1) allSpecs11 89) ∧ (rg90_v = extractOneRowF (mkRowMasks 1) allSpecs11 90)))) ∧ (((rg91_v = extractOneRowF (mkRowMasks 1) allSpecs11 91) ∧ ((rg92_v = extractOneRowF (mkRowMasks 1) allSpecs11 92) ∧ (rg93_v = extractOneRowF (mkRowMasks 1) allSpecs11 93))) ∧ (((rg94_v = extractOneRowF (mkRowMasks 1) allSpecs11 94) ∧ (rg95_v = extractOneRowF (mkRowMasks 1) allSpecs11 95)) ∧ ((rg96_v = extractOneRowF (mkRowMasks 1) allSpecs11 96) ∧ (rg97_v = extractOneRowF (mkRowMasks 1) allSpecs11 97))))))) :=
  And.intro rgB0_0 rgB0_1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg196_v : Option (List (List ZCell)) := by
  guard_target = (fun (_ : ∃ r : Option (List (List Nat)), r = extractOneRowF (mkRowMasks 2) allSpecs11 196 ∧ ?v = encRowOpt 2 0 true r) => Option (List (List ZCell))) (by
    refine ⟨?r, ?h1, ?h2⟩
    case h1 => reduce; rfl
    case h2 => reduce; rfl)
  exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg196_eq : PLift (decRowOpt 2 0 rg196_v = extractOneRowF (mkRowMasks 2) allSpecs11 196) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg197_v : Option (List (List ZCell)) := by
  guard_target = (fun (_ : ∃ r : Option (List (List Nat)), r = extractOneRowF (mkRowMasks 2) allSpecs11 197 ∧ ?v = encRowOpt 2 0 true r) => Option (List (List ZCell))) (by
    refine ⟨?r, ?h1, ?h2⟩
    case h1 => reduce; rfl
    case h2 => reduce; rfl)
  exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg197_eq : PLift (decRowOpt 2 0 rg197_v = extractOneRowF (mkRowMasks 2) allSpecs11 197) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg198_v : Option (List (List ZCell)) := by
  guard_target = (fun (_ : ∃ r : Option (List (List Nat)), r = extractOneRowF (mkRowMasks 2) allSpecs11 198 ∧ ?v = encRowOpt 2 0 true r) => Option (List (List ZCell))) (by
    refine ⟨?r, ?h1, ?h2⟩
    case h1 => reduce; rfl
    case h2 => reduce; rfl)
  exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg198_eq : PLift (decRowOpt 2 0 rg198_v = extractOneRowF (mkRowMasks 2) allSpecs11 198) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg199_v : Option (List (List ZCell)) := by
  guard_target = (fun (_ : ∃ r : Option (List (List Nat)), r = extractOneRowF (mkRowMasks 2) allSpecs11 199 ∧ ?v = encRowOpt 2 0 true r) => Option (List (List ZCell))) (by
    refine ⟨?r, ?h1, ?h2⟩
    case h1 => reduce; rfl
    case h2 => reduce; rfl)
  exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg199_eq : PLift (decRowOpt 2 0 rg199_v = extractOneRowF (mkRowMasks 2) allSpecs11 199) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg200_v : Option (List (List ZCell)) := by
  guard_target = (fun (_ : ∃ r : Option (List (List Nat)), r = extractOneRowF (mkRowMasks 2) allSpecs11 200 ∧ ?v = encRowOpt 2 0 true r) => Option (List (List ZCell))) (by
    refine ⟨?r, ?h1, ?h2⟩
    case h1 => reduce; rfl
    case h2 => reduce; rfl)
  exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg200_eq : PLift (decRowOpt 2 0 rg200_v = extractOneRowF (mkRowMasks 2) allSpecs11 200) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg201_v : Option (List (List ZCell)) := by
  guard_target = (fun (_ : ∃ r : Option (List (List Nat)), r = extractOneRowF (mkRowMasks 2) allSpecs11 201 ∧ ?v = encRowOpt 2 0 true r) => Option (List (List ZCell))) (by
    refine ⟨?r, ?h1, ?h2⟩
    case h1 => reduce; rfl
    case h2 => reduce; rfl)
  exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg201_eq : PLift (decRowOpt 2 0 rg201_v = extractOneRowF (mkRowMasks 2) allSpecs11 201) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg202_v : Option (List (List ZCell)) := by
  guard_target = (fun (_ : ∃ r : Option (List (List Nat)), r = extractOneRowF (mkRowMasks 2) allSpecs11 202 ∧ ?v = encRowOpt 2 0 true r) => Option (List (List ZCell))) (by
    refine ⟨?r, ?h1, ?h2⟩
    case h1 => reduce; rfl
    case h2 => reduce; rfl)
  exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg202_eq : PLift (decRowOpt 2 0 rg202_v = extractOneRowF (mkRowMasks 2) allSpecs11 202) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg203_v : Option (List (List ZCell)) := by
  guard_target = (fun (_ : ∃ r : Option (List (List Nat)), r = extractOneRowF (mkRowMasks 2) allSpecs11 203 ∧ ?v = encRowOpt 2 0 true r) => Option (List (List ZCell))) (by
    refine ⟨?r, ?h1, ?h2⟩
    case h1 => reduce; rfl
    case h2 => reduce; rfl)
  exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg203_eq : PLift (decRowOpt 2 0 rg203_v = extractOneRowF (mkRowMasks 2) allSpecs11 203) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg204_v : Option (List (List ZCell)) := by
  guard_target = (fun (_ : ∃ r : Option (List (List Nat)), r = extractOneRowF (mkRowMasks 2) allSpecs11 204 ∧ ?v = encRowOpt 2 0 true r) => Option (List (List ZCell))) (by
    refine ⟨?r, ?h1, ?h2⟩
    case h1 => reduce; rfl
    case h2 => reduce; rfl)
  exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg204_eq : PLift (decRowOpt 2 0 rg204_v = extractOneRowF (mkRowMasks 2) allSpecs11 204) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg205_v : Option (List (List ZCell)) := by
  guard_target = (fun (_ : ∃ r : Option (List (List Nat)), r = extractOneRowF (mkRowMasks 2) allSpecs11 205 ∧ ?v = encRowOpt 2 0 true r) => Option (List (List ZCell))) (by
    refine ⟨?r, ?h1, ?h2⟩
    case h1 => reduce; rfl
    case h2 => reduce; rfl)
  exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg205_eq : PLift (decRowOpt 2 0 rg205_v = extractOneRowF (mkRowMasks 2) allSpecs11 205) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg206_v : Option (List (List ZCell)) := by
  guard_target = (fun (_ : ∃ r : Option (List (List Nat)), r = extractOneRowF (mkRowMasks 2) allSpecs11 206 ∧ ?v = encRowOpt 2 0 true r) => Option (List (List ZCell))) (by
    refine ⟨?r, ?h1, ?h2⟩
    case h1 => reduce; rfl
    case h2 => reduce; rfl)
  exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg206_eq : PLift (decRowOpt 2 0 rg206_v = extractOneRowF (mkRowMasks 2) allSpecs11 206) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg207_v : Option (List (List ZCell)) := by
  guard_target = (fun (_ : ∃ r : Option (List (List Nat)), r = extractOneRowF (mkRowMasks 2) allSpecs11 207 ∧ ?v = encRowOpt 2 0 true r) => Option (List (List ZCell))) (by
    refine ⟨?r, ?h1, ?h2⟩
    case h1 => reduce; rfl
    case h2 => reduce; rfl)
  exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg207_eq : PLift (decRowOpt 2 0 rg207_v = extractOneRowF (mkRowMasks 2) allSpecs11 207) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg208_v : Option (List (List ZCell)) := by
  guard_target = (fun (_ : ∃ r : Option (List (List Nat)), r = extractOneRowF (mkRowMasks 2) allSpecs11 208 ∧ ?v = encRowOpt 2 0 true r) => Option (List (List ZCell))) (by
    refine ⟨?r, ?h1, ?h2⟩
    case h1 => reduce; rfl
    case h2 => reduce; rfl)
  exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg208_eq : PLift (decRowOpt 2 0 rg208_v = extractOneRowF (mkRowMasks 2) allSpecs11 208) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg209_v : Option (List (List ZCell)) := by
  guard_target = (fun (_ : ∃ r : Option (List (List Nat)), r = extractOneRowF (mkRowMasks 2) allSpecs11 209 ∧ ?v = encRowOpt 2 0 true r) => Option (List (List ZCell))) (by
    refine ⟨?r, ?h1, ?h2⟩
    case h1 => reduce; rfl
    case h2 => reduce; rfl)
  exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg209_eq : PLift (decRowOpt 2 0 rg209_v = extractOneRowF (mkRowMasks 2) allSpecs11 209) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg210_v : Option (List (List ZCell)) := by
  guard_target = (fun (_ : ∃ r : Option (List (List Nat)), r = extractOneRowF (mkRowMasks 2) allSpecs11 210 ∧ ?v = encRowOpt 2 0 true r) => Option (List (List ZCell))) (by
    refine ⟨?r, ?h1, ?h2⟩
    case h1 => reduce; rfl
    case h2 => reduce; rfl)
  exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg210_eq : PLift (decRowOpt 2 0 rg210_v = extractOneRowF (mkRowMasks 2) allSpecs11 210) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg211_v : Option (List (List ZCell)) := by
  guard_target = (fun (_ : ∃ r : Option (List (List Nat)), r = extractOneRowF (mkRowMasks 2) allSpecs11 211 ∧ ?v = encRowOpt 2 0 true r) => Option (List (List ZCell))) (by
    refine ⟨?r, ?h1, ?h2⟩
    case h1 => reduce; rfl
    case h2 => reduce; rfl)
  exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg211_eq : PLift (decRowOpt 2 0 rg211_v = extractOneRowF (mkRowMasks 2) allSpecs11 211) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg212_v : Option (List (List ZCell)) := by
  guard_target = (fun (_ : ∃ r : Option (List (List Nat)), r = extractOneRowF (mkRowMasks 2) allSpecs11 212 ∧ ?v = encRowOpt 2 0 true r) => Option (List (List ZCell))) (by
    refine ⟨?r, ?h1, ?h2⟩
    case h1 => reduce; rfl
    case h2 => reduce; rfl)
  exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg212_eq : PLift (decRowOpt 2 0 rg212_v = extractOneRowF (mkRowMasks 2) allSpecs11 212) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg213_v : Option (List (List ZCell)) := by
  guard_target = (fun (_ : ∃ r : Option (List (List Nat)), r = extractOneRowF (mkRowMasks 2) allSpecs11 213 ∧ ?v = encRowOpt 2 0 true r) => Option (List (List ZCell))) (by
    refine ⟨?r, ?h1, ?h2⟩
    case h1 => reduce; rfl
    case h2 => reduce; rfl)
  exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg213_eq : PLift (decRowOpt 2 0 rg213_v = extractOneRowF (mkRowMasks 2) allSpecs11 213) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg214_v : Option (List (List ZCell)) := by
  guard_target = (fun (_ : ∃ r : Option (List (List Nat)), r = extractOneRowF (mkRowMasks 2) allSpecs11 214 ∧ ?v = encRowOpt 2 0 true r) => Option (List (List ZCell))) (by
    refine ⟨?r, ?h1, ?h2⟩
    case h1 => reduce; rfl
    case h2 => reduce; rfl)
  exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg214_eq : PLift (decRowOpt 2 0 rg214_v = extractOneRowF (mkRowMasks 2) allSpecs11 214) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg215_v : Option (List (List ZCell)) := by
  guard_target = (fun (_ : ∃ r : Option (List (List Nat)), r = extractOneRowF (mkRowMasks 2) allSpecs11 215 ∧ ?v = encRowOpt 2 0 true r) => Option (List (List ZCell))) (by
    refine ⟨?r, ?h1, ?h2⟩
    case h1 => reduce; rfl
    case h2 => reduce; rfl)
  exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg215_eq : PLift (decRowOpt 2 0 rg215_v = extractOneRowF (mkRowMasks 2) allSpecs11 215) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg216_v : Option (List (List ZCell)) := by
  guard_target = (fun (_ : ∃ r : Option (List (List Nat)), r = extractOneRowF (mkRowMasks 2) allSpecs11 216 ∧ ?v = encRowOpt 2 0 true r) => Option (List (List ZCell))) (by
    refine ⟨?r, ?h1, ?h2⟩
    case h1 => reduce; rfl
    case h2 => reduce; rfl)
  exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg216_eq : PLift (decRowOpt 2 0 rg216_v = extractOneRowF (mkRowMasks 2) allSpecs11 216) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg217_v : Option (List (List ZCell)) := by
  guard_target = (fun (_ : ∃ r : Option (List (List Nat)), r = extractOneRowF (mkRowMasks 2) allSpecs11 217 ∧ ?v = encRowOpt 2 0 true r) => Option (List (List ZCell))) (by
    refine ⟨?r, ?h1, ?h2⟩
    case h1 => reduce; rfl
    case h2 => reduce; rfl)
  exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg217_eq : PLift (decRowOpt 2 0 rg217_v = extractOneRowF (mkRowMasks 2) allSpecs11 217) := ⟨by decide +kernel⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg218_v : Option (List (List ZCell)) := by
  guard_target = (fun (_ : ∃ r : Option (List (List Nat)), r = extractOneRowF (mkRowMasks 2) allSpecs11 218 ∧ ?v = encRowOpt 2 0 true r) => Option (List (List ZCell))) (by
    refine ⟨?r, ?h1, ?h2⟩
    case h1 => reduce; rfl
    case h2 => reduce; rfl)
  exact ?v
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
noncomputable def rg218_eq : PLift (decRowOpt 2 0 rg218_v = extractOneRowF (mkRowMasks 2) allSpecs11 218) := ⟨by decide +kernel⟩

end
end EvenEightA524Rows
end EvenEightA524
