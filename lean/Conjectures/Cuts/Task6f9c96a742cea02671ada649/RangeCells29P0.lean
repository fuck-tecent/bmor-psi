import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms29P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

namespace Astra.P29
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def allRoots : PLift (root0.val ≠ 0 ∧ root1.val ≠ 0 ∧ root2.val ≠ 0 ∧ root3.val ≠ 0 ∧ root4.val ≠ 0 ∧ root5.val ≠ 0 ∧ root6.val ≠ 0 ∧ root7.val ≠ 0 ∧ root8.val ≠ 0 ∧ root9.val ≠ 0 ∧ root10.val ≠ 0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price0 : PLift (heads 28 360448 20 360448 (load1 0 20)=initialValues 0) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price1 : PLift (heads 28 360448 20 360448 (load1 1 20)=initialValues 1) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price2 : PLift (heads 28 360448 20 360448 (load1 2 20)=initialValues 2) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price3 : PLift (heads 28 360448 20 360448 (load1 3 20)=initialValues 3) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price4 : PLift (heads 28 360448 20 360448 (load1 4 20)=initialValues 4) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price5 : PLift (heads 28 360448 20 360448 (load1 5 20)=initialValues 5) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price6 : PLift (heads 28 360448 20 360448 (load1 6 20)=initialValues 6) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price7 : PLift (heads 28 360448 20 360448 (load1 7 20)=initialValues 7) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price8 : PLift (heads 28 360448 20 360448 (load1 8 20)=initialValues 8) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price9 : PLift (heads 28 360448 20 360448 (load1 9 20)=initialValues 9) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
noncomputable def price10 : PLift (heads 28 360448 20 360448 (load1 10 20)=initialValues 10) := ⟨by decide +kernel⟩
end Astra.P29

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P29
def route2R5 : Route := ⟨⟨5,4,0⟩,⟨5,4,0⟩,720896,0,0,15552582,4171798,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R5 := held (operate true 28 360448 20 5 load1 load1 route2R5)
def route2R4 : Route := ⟨⟨4,5,0⟩,⟨5,4,0⟩,720896,0,0,2587664,702690,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R4 := held (operate true 28 360448 20 4 load1 load1 route2R4)
def route2R3 : Route := ⟨⟨3,6,0⟩,⟨4,5,0⟩,720896,0,0,415780,114386,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R3 := held (operate true 28 360448 20 3 load1 load1 route2R3)
def route2R2 : Route := ⟨⟨3,6,0⟩,⟨3,6,0⟩,720896,0,0,63537,17917,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R2 := held (operate true 28 360448 20 2 load1 load1 route2R2)
def route2R1 : Route := ⟨⟨2,10,0⟩,⟨2,10,0⟩,720896,0,0,9588,2922,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R1 := held (operate true 28 360448 20 1 load1 load1 route2R1)
def route2R0 : Route := ⟨⟨2,10,0⟩,⟨2,10,0⟩,720896,0,0,1156,374,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R0 := held (operate true 28 360448 20 0 load1 load1 route2R0)
end Astra.P29
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P29
def route2R12 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,113661,20,1582783874539,0,14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R12 := held (operate true 28 360448 20 12 load1 load1 route2R12)
def route2R11 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,474109,20,349199667606,0,15⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R11 := held (operate true 28 360448 20 11 load1 load1 route2R11)
def route2R10 : Route := ⟨⟨13,6,3⟩,⟨0,1,0⟩,326252,394644,20,78425811019,21878169343,13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R10 := held (operate true 28 360448 20 10 load1 load1 route2R10)
def route2R9 : Route := ⟨⟨11,14,3⟩,⟨11,14,3⟩,686700,34196,20,17037863844,4453229922,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R9 := held (operate true 28 360448 20 9 load1 load1 route2R9)
def route2R8 : Route := ⟨⟨9,2,0⟩,⟨9,2,0⟩,720896,0,0,3017949009,792368233,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R8 := held (operate true 28 360448 20 8 load1 load1 route2R8)
def route2R7 : Route := ⟨⟨7,2,0⟩,⟨9,2,0⟩,720896,0,0,528900666,139628346,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R7 := held (operate true 28 360448 20 7 load1 load1 route2R7)
def route2R6 : Route := ⟨⟨6,3,0⟩,⟨6,3,0⟩,720896,0,0,91462890,24311675,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z2R6 := held (operate true 28 360448 20 6 load1 load1 route2R6)
end Astra.P29
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P29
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
  | 0,_ => reload 28 360448 raw2 0 20
  | 1,_ => Joining.fold 28 360448 (raw2 0) (raw2 1)
  | 2,_ => reload 28 360448 raw2 2 20
  | 3,_ => Joining.fold 28 360448 (raw2 2) (raw2 3)
  | 4,_ => Joining.fold 28 360448 (raw2 3) (raw2 4)
  | 5,_ => Joining.fold 28 360448 (raw2 4) (raw2 5)
  | 6,_ => reload 28 360448 raw2 6 20
  | 7,_ => reload 28 360448 raw2 7 20
  | 8,_ => Joining.fold 28 360448 (raw2 7) (raw2 8)
  | 9,_ => reload 28 360448 raw2 9 20
  | 10,_ => reload 28 360448 raw2 10 20
  | _,_ => 0
noncomputable def fee2 := amount raw2
end Astra.P29
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to store exact first two scalar moments of the reusable input limbs. -/

namespace Astra.P29
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C0 := held (Collapse.balance 28 360448 load2 fee2 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C1 := held (Collapse.balance 28 360448 load2 fee2 1)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C2 := held (Collapse.balance 28 360448 load2 fee2 2)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C3 := held (Collapse.balance 28 360448 load2 fee2 3)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C4 := held (Collapse.balance 28 360448 load2 fee2 4)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C5 := held (Collapse.balance 28 360448 load2 fee2 5)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def bill2C6 := held (Collapse.balance 28 360448 load2 fee2 6)
noncomputable def book2 : Nat → Nat
  | 0 => bill2C0.val-1
  | 1 => bill2C1.val-1
  | 2 => bill2C2.val-1
  | 3 => bill2C3.val-1
  | 4 => bill2C4.val-1
  | 5 => bill2C5.val-1
  | 6 => bill2C6.val-1
  | _ => 0
end Astra.P29
end
