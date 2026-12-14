import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms3P4
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells41P2
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells47P1

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P47
def route4R11 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,11600,20,1109532190010,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R11 := held (operate true 46 217088 20 11 load2 load2 route4R11)
def route4R10 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,228688,20,284827812951,0,15⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R10 := held (operate true 46 217088 20 10 load2 load2 route4R10)
def route4R9 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,6782,427394,20,71778744766,0,14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R9 := held (operate true 46 217088 20 9 load2 load2 route4R9)
def route4R8 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,223870,210306,20,17692858700,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R8 := held (operate true 46 217088 20 8 load2 load2 route4R8)
def route4R1 : Route := ⟨⟨5,4,0⟩,⟨0,1,0⟩,434176,0,0,177406,28442,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R1 := held (operate true 46 217088 20 1 load2 load2 route4R1)
def route4R0 : Route := ⟨⟨5,4,0⟩,⟨5,4,0⟩,434176,0,0,11449,938,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R0 := held (operate true 46 217088 20 0 load2 load2 route4R0)
def route4R7 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,434176,0,0,4244976216,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R7 := held (Collapse.priceWord 46 7 book2 book2 + 1)
def route4R6 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,434176,0,0,985176182,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R6 := held (Collapse.priceWord 46 6 book2 book2 + 1)
def route4R5 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,434176,0,0,219346450,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R5 := held (Collapse.priceWord 46 5 book2 book2 + 1)
def route4R4 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,434176,0,0,46186805,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R4 := held (Collapse.priceWord 46 4 book2 book2 + 1)
def route4R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,434176,0,0,8904386,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R3 := held (Collapse.priceWord 46 3 book2 book2 + 1)
def route4R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,434176,0,0,1462991,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R2 := held (Collapse.priceWord 46 2 book2 book2 + 1)
end Astra.P47
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P47
noncomputable def raw4 : Nat → SliceKey
  | 0 => ⟨route4R0,z4R0.val-1⟩
  | 1 => ⟨route4R1,z4R1.val-1⟩
  | 2 => ⟨route4R2,z4R2.val-1⟩
  | 3 => ⟨route4R3,z4R3.val-1⟩
  | 4 => ⟨route4R4,z4R4.val-1⟩
  | 5 => ⟨route4R5,z4R5.val-1⟩
  | 6 => ⟨route4R6,z4R6.val-1⟩
  | 7 => ⟨route4R7,z4R7.val-1⟩
  | 8 => ⟨route4R8,z4R8.val-1⟩
  | 9 => ⟨route4R9,z4R9.val-1⟩
  | 10 => ⟨route4R10,z4R10.val-1⟩
  | 11 => ⟨route4R11,z4R11.val-1⟩
  | _ => nilKey
noncomputable def load4 := reload 46 217088 raw4
noncomputable def fee4 := amount raw4
end Astra.P47
end
