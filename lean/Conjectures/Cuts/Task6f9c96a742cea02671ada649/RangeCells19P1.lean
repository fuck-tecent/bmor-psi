import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells31P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells13P3
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms19P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells19P0

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to bound memory by a disjoint restricted convolution on prime residues. -/

namespace Astra.P19.Half3B0
def cfg8 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,833316,297180,20,29898950414,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored8 := held (Split.run 18 565248 8 7 false load1 load2 cfg8)
def cfg7 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1130496,0,0,5822811821,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored7 := held (Collapse.priceWord 18 7 (Astra.Split.sideAmount false 7 initialValues) book2 + 1)
end Astra.P19.Half3B0
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P19
def route3R5 : Route := ⟨⟨8,2,0⟩,⟨0,1,0⟩,1130496,0,0,191905412,51164642,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R5 := held (operate false 18 565248 20 5 load1 load2 route3R5)
def route3R4 : Route := ⟨⟨7,2,0⟩,⟨8,2,0⟩,1130496,0,0,32436525,8613625,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R4 := held (operate false 18 565248 20 4 load1 load2 route3R4)
def route3R3 : Route := ⟨⟨6,3,0⟩,⟨6,3,0⟩,1130496,0,0,5196709,1375715,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R3 := held (operate false 18 565248 20 3 load1 load2 route3R3)
def route3R2 : Route := ⟨⟨6,3,0⟩,⟨6,3,0⟩,1130496,0,0,777888,205184,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R2 := held (operate false 18 565248 20 2 load1 load2 route3R2)
def route3R1 : Route := ⟨⟨3,6,0⟩,⟨3,6,0⟩,1130496,0,0,101629,25614,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R1 := held (operate false 18 565248 20 1 load1 load2 route3R1)
def route3R0 : Route := ⟨⟨3,6,0⟩,⟨3,6,0⟩,1130496,0,0,8381,1764,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R0 := held (operate false 18 565248 20 0 load1 load2 route3R0)
def route3R6 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1130496,0,0,1090858785,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R6 := held (Collapse.priceWord 18 6 (Astra.Split.sideAmount false 7 initialValues) book2 + 1)
end Astra.P19
end
