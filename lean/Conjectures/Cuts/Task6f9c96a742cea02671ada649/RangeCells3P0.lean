import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells37P3
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms3P6
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

namespace Astra.P3
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def allRoots : PLift (root0.val ≠ 0 ∧ root1.val ≠ 0 ∧ root2.val ≠ 0 ∧ root3.val ≠ 0 ∧ root4.val ≠ 0 ∧ root5.val ≠ 0 ∧ root6.val ≠ 0 ∧ root7.val ≠ 0 ∧ root8.val ≠ 0 ∧ root9.val ≠ 0 ∧ root10.val ≠ 0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price0 : PLift (heads 2 6631424 20 6631424 (load1 0 20)=initialValues 0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price1 : PLift (heads 2 6631424 20 6631424 (load1 1 20)=initialValues 1) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price2 : PLift (heads 2 6631424 20 6631424 (load1 2 20)=initialValues 2) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price3 : PLift (heads 2 6631424 20 6631424 (load1 3 20)=initialValues 3) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price4 : PLift (heads 2 6631424 20 6631424 (load1 4 20)=initialValues 4) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price5 : PLift (heads 2 6631424 20 6631424 (load1 5 20)=initialValues 5) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price6 : PLift (heads 2 6631424 20 6631424 (load1 6 20)=initialValues 6) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price7 : PLift (heads 2 6631424 20 6631424 (load1 7 20)=initialValues 7) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price8 : PLift (heads 2 6631424 20 6631424 (load1 8 20)=initialValues 8) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price9 : PLift (heads 2 6631424 20 6631424 (load1 9 20)=initialValues 9) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price10 : PLift (heads 2 6631424 20 6631424 (load1 10 20)=initialValues 10) := ⟨by decide +kernel⟩
end Astra.P3

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P3
def route2R5 : Route := ⟨⟨4,2,2⟩,⟨5,2,2⟩,13262848,0,0,10653332,2907984,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R5 := held (operate true 2 6631424 20 5 load1 load1 route2R5)
def route2R4 : Route := ⟨⟨4,2,2⟩,⟨4,2,2⟩,13262848,0,0,1869901,515574,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R4 := held (operate true 2 6631424 20 4 load1 load1 route2R4)
def route2R3 : Route := ⟨⟨3,3,2⟩,⟨3,3,2⟩,13262848,0,0,316956,88392,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R3 := held (operate true 2 6631424 20 3 load1 load1 route2R3)
def route2R2 : Route := ⟨⟨3,3,2⟩,⟨3,3,2⟩,13262848,0,0,51214,14636,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R2 := held (operate true 2 6631424 20 2 load1 load1 route2R2)
def route2R1 : Route := ⟨⟨2,5,2⟩,⟨2,5,2⟩,13262848,0,0,8184,2474,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R1 := held (operate true 2 6631424 20 1 load1 load1 route2R1)
def route2R0 : Route := ⟨⟨2,5,2⟩,⟨2,5,2⟩,13262848,0,0,1089,339,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R0 := held (operate true 2 6631424 20 0 load1 load1 route2R0)
end Astra.P3
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P3
def route2R12 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,4764583,20,813321200615,0,15⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R12 := held (operate true 2 6631424 20 12 load1 load1 route2R12)
def route2R11 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1738262,9657745,20,188624480948,0,14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R11 := held (operate true 2 6631424 20 11 load1 load1 route2R11)
def route2R10 : Route := ⟨⟨12,2,3⟩,⟨0,1,0⟩,8369686,4893162,20,45067661574,12950418349,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R10 := held (operate true 2 6631424 20 10 load1 load1 route2R10)
def route2R9 : Route := ⟨⟨10,2,0⟩,⟨10,2,0⟩,13262848,0,0,9452786834,2522579282,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R9 := held (operate true 2 6631424 20 9 load1 load1 route2R9)
def route2R8 : Route := ⟨⟨8,2,0⟩,⟨10,2,0⟩,13262848,0,0,1764455002,472711540,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R8 := held (operate true 2 6631424 20 8 load1 load1 route2R8)
def route2R7 : Route := ⟨⟨7,2,0⟩,⟨8,2,0⟩,13262848,0,0,325900978,87727938,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R7 := held (operate true 2 6631424 20 7 load1 load1 route2R7)
def route2R6 : Route := ⟨⟨5,2,2⟩,⟨5,2,2⟩,13262848,0,0,59409118,16087797,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R6 := held (operate true 2 6631424 20 6 load1 load1 route2R6)
end Astra.P3
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P3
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
  | _ => nilKey
noncomputable def load2 : Nat → Nat → Nat
  | 0,_ => reload 2 6631424 raw2 0 20
  | 1,_ => Joining.fold 2 6631424 (raw2 0) (raw2 1)
  | 2,_ => reload 2 6631424 raw2 2 20
  | 3,_ => Joining.fold 2 6631424 (raw2 2) (raw2 3)
  | 4,_ => reload 2 6631424 raw2 4 20
  | 5,_ => Joining.fold 2 6631424 (raw2 4) (raw2 5)
  | 6,_ => Joining.fold 2 6631424 (raw2 5) (raw2 6)
  | 7,_ => reload 2 6631424 raw2 7 20
  | 8,_ => Joining.fold 2 6631424 (raw2 7) (raw2 8)
  | 9,_ => Joining.fold 2 6631424 (raw2 8) (raw2 9)
  | 10,_ => reload 2 6631424 raw2 10 20
  | _,_ => 0
noncomputable def fee2 := amount raw2
end Astra.P3
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to store exact first two scalar moments of the reusable input limbs. -/

namespace Astra.P3
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C0 := held (Collapse.balance 2 6631424 load2 fee2 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C1 := held (Collapse.balance 2 6631424 load2 fee2 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C2 := held (Collapse.balance 2 6631424 load2 fee2 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C3 := held (Collapse.balance 2 6631424 load2 fee2 3)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C4 := held (Collapse.balance 2 6631424 load2 fee2 4)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C5 := held (Collapse.balance 2 6631424 load2 fee2 5)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C6 := held (Collapse.balance 2 6631424 load2 fee2 6)
noncomputable def book2 : Nat → Nat
  | 0 => bill2C0.val-1
  | 1 => bill2C1.val-1
  | 2 => bill2C2.val-1
  | 3 => bill2C3.val-1
  | 4 => bill2C4.val-1
  | 5 => bill2C5.val-1
  | 6 => bill2C6.val-1
  | _ => 0
end Astra.P3
end
