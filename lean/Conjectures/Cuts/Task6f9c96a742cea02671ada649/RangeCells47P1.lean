import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms7P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms47P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells47P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P47
def route2R17 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,143218,20,495083552700,0,15⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R17 := held (operate true 46 217088 20 17 load1 load1 route2R17)
def route2R16 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,360306,20,173185396734,0,15⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R16 := held (operate true 46 217088 20 16 load1 load1 route2R16)
def route2R15 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,138402,295774,20,61482243874,0,13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R15 := held (operate true 46 217088 20 15 load1 load1 route2R15)
def route2R14 : Route := ⟨⟨12,10,3⟩,⟨0,1,0⟩,355490,78686,20,22109691749,7305480801,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R14 := held (operate true 46 217088 20 14 load1 load1 route2R14)
def route2R13 : Route := ⟨⟨10,2,0⟩,⟨10,2,0⟩,434176,0,0,6834707786,2207532590,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R13 := held (operate true 46 217088 20 13 load1 load1 route2R13)
def route2R12 : Route := ⟨⟨9,2,0⟩,⟨10,2,0⟩,434176,0,0,2044400582,661030740,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R12 := held (operate true 46 217088 20 12 load1 load1 route2R12)
def route2R11 : Route := ⟨⟨7,2,0⟩,⟨9,2,0⟩,434176,0,0,608468240,196983208,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R11 := held (operate true 46 217088 20 11 load1 load1 route2R11)
def route2R10 : Route := ⟨⟨6,3,0⟩,⟨6,3,0⟩,434176,0,0,180045086,58369997,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R10 := held (operate true 46 217088 20 10 load1 load1 route2R10)
def route2R9 : Route := ⟨⟨6,3,0⟩,⟨6,3,0⟩,434176,0,0,52912334,17183208,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R9 := held (operate true 46 217088 20 9 load1 load1 route2R9)
end Astra.P47
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P47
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
  | 15 => ⟨route2R15,z2R15.val-1⟩
  | 16 => ⟨route2R16,z2R16.val-1⟩
  | 17 => ⟨route2R17,z2R17.val-1⟩
  | _ => nilKey
noncomputable def load2 : Nat → Nat → Nat
  | 0,_ => reload 46 217088 raw2 0 20
  | 1,_ => Joining.fold 46 217088 (raw2 0) (raw2 1)
  | 2,_ => Joining.fold 46 217088 (raw2 1) (raw2 2)
  | 3,_ => reload 46 217088 raw2 3 20
  | 4,_ => Joining.fold 46 217088 (raw2 3) (raw2 4)
  | 5,_ => Joining.fold 46 217088 (raw2 4) (raw2 5)
  | 6,_ => Joining.fold 46 217088 (raw2 5) (raw2 6)
  | 7,_ => Joining.fold 46 217088 (raw2 6) (raw2 7)
  | 8,_ => Joining.fold 46 217088 (raw2 7) (raw2 8)
  | 9,_ => reload 46 217088 raw2 9 20
  | 10,_ => Joining.fold 46 217088 (raw2 9) (raw2 10)
  | 11,_ => reload 46 217088 raw2 11 20
  | 12,_ => Joining.fold 46 217088 (raw2 11) (raw2 12)
  | 13,_ => Joining.fold 46 217088 (raw2 12) (raw2 13)
  | 14,_ => reload 46 217088 raw2 14 20
  | _,_ => 0
noncomputable def fee2 := amount raw2
end Astra.P47
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to store exact first two scalar moments of the reusable input limbs. -/

namespace Astra.P47
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C0 := held (Collapse.balance 46 217088 load2 fee2 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C1 := held (Collapse.balance 46 217088 load2 fee2 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C2 := held (Collapse.balance 46 217088 load2 fee2 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C3 := held (Collapse.balance 46 217088 load2 fee2 3)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C4 := held (Collapse.balance 46 217088 load2 fee2 4)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C5 := held (Collapse.balance 46 217088 load2 fee2 5)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C6 := held (Collapse.balance 46 217088 load2 fee2 6)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C7 := held (Collapse.balance 46 217088 load2 fee2 7)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C8 := held (Collapse.balance 46 217088 load2 fee2 8)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C9 := held (Collapse.balance 46 217088 load2 fee2 9)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C10 := held (Collapse.balance 46 217088 load2 fee2 10)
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
  | 9 => bill2C9.val-1
  | 10 => bill2C10.val-1
  | _ => 0
end Astra.P47
end
