import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells43P3
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms17P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells17P0

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to bound memory by a disjoint restricted convolution on prime residues. -/

namespace Astra.P17.Half3B0
def cfg8 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1277952,0,0,8682685742,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored8 := held (Collapse.priceWord 16 8 (Astra.Split.sideAmount false 7 initialValues) book2 + 1)
def cfg7 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1277952,0,0,1895128299,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored7 := held (Collapse.priceWord 16 7 (Astra.Split.sideAmount false 7 initialValues) book2 + 1)
end Astra.P17.Half3B0
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P17
def route3R6 : Route := ⟨⟨8,2,0⟩,⟨0,1,0⟩,1277952,0,0,397416829,111403788,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R6 := held (operate false 16 638976 20 6 load1 load2 route3R6)
def route3R5 : Route := ⟨⟨7,2,0⟩,⟨8,2,0⟩,1277952,0,0,78378892,21900839,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R5 := held (operate false 16 638976 20 5 load1 load2 route3R5)
def route3R4 : Route := ⟨⟨6,3,0⟩,⟨7,2,0⟩,1277952,0,0,14858666,4134937,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R4 := held (operate false 16 638976 20 4 load1 load2 route3R4)
def route3R3 : Route := ⟨⟨6,3,0⟩,⟨6,3,0⟩,1277952,0,0,2680892,743701,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R3 := held (operate false 16 638976 20 3 load1 load2 route3R3)
def route3R2 : Route := ⟨⟨4,4,0⟩,⟨4,4,0⟩,1277952,0,0,454100,125146,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R2 := held (operate false 16 638976 20 2 load1 load2 route3R2)
def route3R1 : Route := ⟨⟨3,6,0⟩,⟨3,6,0⟩,1277952,0,0,66016,17340,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R1 := held (operate false 16 638976 20 1 load1 load2 route3R1)
def route3R0 : Route := ⟨⟨3,6,0⟩,⟨3,6,0⟩,1277952,0,0,5928,1299,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R0 := held (operate false 16 638976 20 0 load1 load2 route3R0)
end Astra.P17
end
