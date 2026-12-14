import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells47P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells43P1

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P43
def route4R10 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,23888,20,1294507700870,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R10 := held (operate true 42 237568 20 10 load2 load2 route4R10)
def route4R9 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,0,261456,20,292234399916,0,15⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R9 := held (operate true 42 237568 20 9 load2 load2 route4R9)
def route4R8 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,60030,415106,20,64511489142,0,14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R8 := held (operate true 42 237568 20 8 load2 load2 route4R8)
def route4R7 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,297598,177538,20,13857188684,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R7 := held (operate true 42 237568 20 7 load2 load2 route4R7)
def route4R1 : Route := ⟨⟨5,4,0⟩,⟨0,1,0⟩,475136,0,0,302808,43656,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R1 := held (operate true 42 237568 20 1 load2 load2 route4R1)
def route4R0 : Route := ⟨⟨5,4,0⟩,⟨5,4,0⟩,475136,0,0,17424,966,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R0 := held (operate true 42 237568 20 0 load2 load2 route4R0)
def route4R6 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,475136,0,0,2876835748,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R6 := held (Collapse.priceWord 42 6 book2 book2 + 1)
def route4R5 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,475136,0,0,572171336,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R5 := held (Collapse.priceWord 42 5 book2 book2 + 1)
def route4R4 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,475136,0,0,107622788,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R4 := held (Collapse.priceWord 42 4 book2 book2 + 1)
def route4R3 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,475136,0,0,18621544,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R3 := held (Collapse.priceWord 42 3 book2 book2 + 1)
def route4R2 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,475136,0,0,2765497,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z4R2 := held (Collapse.priceWord 42 2 book2 book2 + 1)
end Astra.P43
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to assemble the coefficient windows and their integer totals. -/

namespace Astra.P43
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
  | _ => nilKey
noncomputable def load4 := reload 42 237568 raw4
noncomputable def fee4 := amount raw4
end Astra.P43
end
