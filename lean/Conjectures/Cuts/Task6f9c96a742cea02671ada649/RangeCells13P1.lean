import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells43P4
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms13P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells13P0

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to bound memory by a disjoint restricted convolution on prime residues. -/

namespace Astra.P13.Half3B0
def cfg8 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1501423,227089,20,19352299891,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored8 := held (Split.run 12 864256 8 7 false load1 load2 cfg8)
def cfg7 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1728512,0,0,3927230307,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored7 := held (Collapse.priceWord 12 7 (Astra.Split.sideAmount false 7 initialValues) book2 + 1)
end Astra.P13.Half3B0
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P13
def route3R6 : Route := ⟨⟨9,2,0⟩,⟨0,1,0⟩,1728512,0,0,766689329,204844166,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R6 := held (operate false 12 864256 20 6 load1 load2 route3R6)
def route3R5 : Route := ⟨⟨8,2,0⟩,⟨9,2,0⟩,1728512,0,0,140699623,37417613,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R5 := held (operate false 12 864256 20 5 load1 load2 route3R5)
def route3R4 : Route := ⟨⟨7,2,0⟩,⟨8,2,0⟩,1728512,0,0,24817592,6556876,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R4 := held (operate false 12 864256 20 4 load1 load2 route3R4)
def route3R3 : Route := ⟨⟨6,3,0⟩,⟨6,3,0⟩,1728512,0,0,4156279,1091301,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R3 := held (operate false 12 864256 20 3 load1 load2 route3R3)
def route3R2 : Route := ⟨⟨5,4,0⟩,⟨5,4,0⟩,1728512,0,0,652344,169702,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R2 := held (operate false 12 864256 20 2 load1 load2 route3R2)
def route3R1 : Route := ⟨⟨3,6,0⟩,⟨3,6,0⟩,1728512,0,0,89181,21918,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R1 := held (operate false 12 864256 20 1 load1 load2 route3R1)
def route3R0 : Route := ⟨⟨3,6,0⟩,⟨3,6,0⟩,1728512,0,0,7714,1572,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R0 := held (operate false 12 864256 20 0 load1 load2 route3R0)
end Astra.P13
end
