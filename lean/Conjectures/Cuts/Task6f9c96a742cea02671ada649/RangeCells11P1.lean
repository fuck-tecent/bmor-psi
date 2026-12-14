import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells29P2
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms11P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells11P0

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to bound memory by a disjoint restricted convolution on prime residues. -/

namespace Astra.P11.Half3B0
def cfg8 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,1462210,626750,20,34173412696,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored8 := held (Split.run 10 1044480 8 7 false load1 load2 cfg8)
def cfg7 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,2088960,0,0,6577165006,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored7 := held (Collapse.priceWord 10 7 (Astra.Split.sideAmount false 7 initialValues) book2 + 1)
end Astra.P11.Half3B0
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P11
def route3R5 : Route := ⟨⟨8,2,0⟩,⟨0,1,0⟩,2088960,0,0,211738686,55663389,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R5 := held (operate false 10 1044480 20 5 load1 load2 route3R5)
def route3R4 : Route := ⟨⟨7,2,0⟩,⟨8,2,0⟩,2088960,0,0,35381739,9254845,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R4 := held (operate false 10 1044480 20 4 load1 load2 route3R4)
def route3R3 : Route := ⟨⟨6,3,0⟩,⟨6,3,0⟩,2088960,0,0,5604119,1459273,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R3 := held (operate false 10 1044480 20 3 load1 load2 route3R3)
def route3R2 : Route := ⟨⟨6,3,0⟩,⟨5,4,0⟩,2088960,0,0,829232,215036,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R2 := held (operate false 10 1044480 20 2 load1 load2 route3R2)
def route3R1 : Route := ⟨⟨3,5,0⟩,⟨3,5,0⟩,2088960,0,0,107182,26519,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R1 := held (operate false 10 1044480 20 1 load1 load2 route3R1)
def route3R0 : Route := ⟨⟨3,5,0⟩,⟨3,5,0⟩,2088960,0,0,8790,1812,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R0 := held (operate false 10 1044480 20 0 load1 load2 route3R0)
def route3R6 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,2088960,0,0,1217556918,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R6 := held (Collapse.priceWord 10 6 (Astra.Split.sideAmount false 7 initialValues) book2 + 1)
end Astra.P11
end
