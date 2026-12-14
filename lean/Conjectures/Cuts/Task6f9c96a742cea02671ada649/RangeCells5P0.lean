import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeRows19
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms5P3
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

namespace Astra.P5
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def allRoots : PLift (root0.val ≠ 0 ∧ root1.val ≠ 0 ∧ root2.val ≠ 0 ∧ root3.val ≠ 0 ∧ root4.val ≠ 0 ∧ root5.val ≠ 0 ∧ root6.val ≠ 0 ∧ root7.val ≠ 0 ∧ root8.val ≠ 0 ∧ root9.val ≠ 0 ∧ root10.val ≠ 0 ∧ root11.val ≠ 0 ∧ root12.val ≠ 0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price0 : PLift (heads 4 2842624 20 2842624 (load1 0 20)=initialValues 0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price1 : PLift (heads 4 2842624 20 2842624 (load1 1 20)=initialValues 1) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price2 : PLift (heads 4 2842624 20 2842624 (load1 2 20)=initialValues 2) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price3 : PLift (heads 4 2842624 20 2842624 (load1 3 20)=initialValues 3) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price4 : PLift (heads 4 2842624 20 2842624 (load1 4 20)=initialValues 4) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price5 : PLift (heads 4 2842624 20 2842624 (load1 5 20)=initialValues 5) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price6 : PLift (heads 4 2842624 20 2842624 (load1 6 20)=initialValues 6) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price7 : PLift (heads 4 2842624 20 2842624 (load1 7 20)=initialValues 7) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price8 : PLift (heads 4 2842624 20 2842624 (load1 8 20)=initialValues 8) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price9 : PLift (heads 4 2842624 20 2842624 (load1 9 20)=initialValues 9) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price10 : PLift (heads 4 2842624 20 2842624 (load1 10 20)=initialValues 10) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price11 : PLift (heads 4 2842624 20 2842624 (load1 11 20)=initialValues 11) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price12 : PLift (heads 4 2842624 20 2842624 (load1 12 20)=initialValues 12) := ⟨by decide +kernel⟩
end Astra.P5

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P5
def route2R6 : Route := ⟨⟨5,4,0⟩,⟨5,4,0⟩,5685248,0,0,8698964,2657765,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R6 := held (operate true 4 2842624 20 6 load1 load1 route2R6)
def route2R5 : Route := ⟨⟨4,4,0⟩,⟨5,4,0⟩,5685248,0,0,1961184,604394,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R5 := held (operate true 4 2842624 20 5 load1 load1 route2R5)
def route2R4 : Route := ⟨⟨3,4,0⟩,⟨4,4,0⟩,5685248,0,0,432010,134378,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R4 := held (operate true 4 2842624 20 4 load1 load1 route2R4)
def route2R3 : Route := ⟨⟨3,4,0⟩,⟨3,4,0⟩,5685248,0,0,91848,29032,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R3 := held (operate true 4 2842624 20 3 load1 load1 route2R3)
def route2R2 : Route := ⟨⟨3,4,0⟩,⟨3,4,0⟩,5685248,0,0,19041,6238,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R2 := held (operate true 4 2842624 20 2 load1 load1 route2R2)
def route2R1 : Route := ⟨⟨2,2,2⟩,⟨2,2,2⟩,5685248,0,0,3950,1342,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R1 := held (operate true 4 2842624 20 1 load1 load1 route2R1)
def route2R0 : Route := ⟨⟨2,2,2⟩,⟨2,2,2⟩,5685248,0,0,625,224,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R0 := held (operate true 4 2842624 20 0 load1 load1 route2R0)
end Astra.P5
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P5
def route2R14 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,2374100,20,541914875960,0,15⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R14 := held (operate true 4 2842624 20 14 load1 load1 route2R14)
def route2R13 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,387850,4828874,20,154589652028,0,14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R13 := held (operate true 4 2842624 20 13 load1 load1 route2R13)
def route2R12 : Route := ⟨⟨12,4,3⟩,⟨0,1,0⟩,3230474,2454774,20,45272457645,14426373750,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R12 := held (operate true 4 2842624 20 12 load1 load1 route2R12)
def route2R11 : Route := ⟨⟨11,4,3⟩,⟨11,4,3⟩,5685248,0,0,12453591358,3715459320,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R11 := held (operate true 4 2842624 20 11 load1 load1 route2R11)
def route2R10 : Route := ⟨⟨9,2,0⟩,⟨9,2,0⟩,5685248,0,0,2962376855,886612633,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R10 := held (operate true 4 2842624 20 10 load1 load1 route2R10)
def route2R9 : Route := ⟨⟨7,2,0⟩,⟨9,2,0⟩,5685248,0,0,699715020,210200300,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R9 := held (operate true 4 2842624 20 9 load1 load1 route2R9)
def route2R8 : Route := ⟨⟨6,2,0⟩,⟨7,2,0⟩,5685248,0,0,163882869,49451212,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R8 := held (operate true 4 2842624 20 8 load1 load1 route2R8)
def route2R7 : Route := ⟨⟨5,4,0⟩,⟨5,4,0⟩,5685248,0,0,37991682,11526716,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R7 := held (operate true 4 2842624 20 7 load1 load1 route2R7)
end Astra.P5
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P5
noncomputable def raw2 : Nat → SliceKey
  | 0 => ⟨route2R0,z2R0.val-1⟩
  | 1 => ⟨route2R1,z2R1.val-1⟩
  | 2 => ⟨route2R2,z2R2.val-1⟩
  | 3 => ⟨route2R3,z2R3.val-1⟩
  | 4 => ⟨route2R4,z2R4.val-1⟩
  | 5 => ⟨route2R5,z2R5.val-1⟩
  | 6 => ⟨route2R6,z2R6.val-1⟩
  | 7 => ⟨route2R7,z2R7.val-1⟩
  | 8 => ⟨route2R8,z2R8.val-1⟩
  | 9 => ⟨route2R9,z2R9.val-1⟩
  | 10 => ⟨route2R10,z2R10.val-1⟩
  | 11 => ⟨route2R11,z2R11.val-1⟩
  | 12 => ⟨route2R12,z2R12.val-1⟩
  | 13 => ⟨route2R13,z2R13.val-1⟩
  | 14 => ⟨route2R14,z2R14.val-1⟩
  | _ => nilKey
noncomputable def load2 : Nat → Nat → Nat
  | 0,_ => reload 4 2842624 raw2 0 20
  | 1,_ => Joining.fold 4 2842624 (raw2 0) (raw2 1)
  | 2,_ => reload 4 2842624 raw2 2 20
  | 3,_ => Joining.fold 4 2842624 (raw2 2) (raw2 3)
  | 4,_ => Joining.fold 4 2842624 (raw2 3) (raw2 4)
  | 5,_ => Joining.fold 4 2842624 (raw2 4) (raw2 5)
  | 6,_ => Joining.fold 4 2842624 (raw2 5) (raw2 6)
  | 7,_ => Joining.fold 4 2842624 (raw2 6) (raw2 7)
  | 8,_ => reload 4 2842624 raw2 8 20
  | 9,_ => Joining.fold 4 2842624 (raw2 8) (raw2 9)
  | 10,_ => Joining.fold 4 2842624 (raw2 9) (raw2 10)
  | 11,_ => reload 4 2842624 raw2 11 20
  | 12,_ => reload 4 2842624 raw2 12 20
  | _,_ => 0
noncomputable def fee2 := amount raw2
end Astra.P5
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to store exact first two scalar moments of the reusable input limbs. -/

namespace Astra.P5
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C0 := held (Collapse.balance 4 2842624 load2 fee2 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C1 := held (Collapse.balance 4 2842624 load2 fee2 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C2 := held (Collapse.balance 4 2842624 load2 fee2 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C3 := held (Collapse.balance 4 2842624 load2 fee2 3)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C4 := held (Collapse.balance 4 2842624 load2 fee2 4)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C5 := held (Collapse.balance 4 2842624 load2 fee2 5)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C6 := held (Collapse.balance 4 2842624 load2 fee2 6)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C7 := held (Collapse.balance 4 2842624 load2 fee2 7)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C8 := held (Collapse.balance 4 2842624 load2 fee2 8)
noncomputable def book2 : Nat → Nat
  | 0 => bill2C0.val-1
  | 1 => bill2C1.val-1
  | 2 => bill2C2.val-1
  | 3 => bill2C3.val-1
  | 4 => bill2C4.val-1
  | 5 => bill2C5.val-1
  | 6 => bill2C6.val-1
  | 7 => bill2C7.val-1
  | 8 => bill2C8.val-1
  | _ => 0
end Astra.P5
end
