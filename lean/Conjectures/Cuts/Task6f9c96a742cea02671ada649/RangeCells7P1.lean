import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells19P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms7P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells7P0

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to bound memory by a disjoint restricted convolution on prime residues. -/

namespace Astra.P7.Half3B0
def cfg7 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,2082723,1529949,20,60021366451,0,13⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored7 := held (Split.run 6 1806336 7 6 false load1 load2 cfg7)
def cfg6 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,3612672,0,0,9027652485,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored6 := held (Collapse.priceWord 6 6 (Astra.Split.sideAmount false 6 initialValues) book2 + 1)
end Astra.P7.Half3B0
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P7
def route3R5 : Route := ⟨⟨9,2,0⟩,⟨0,1,0⟩,3612672,0,0,1296303933,301730594,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R5 := held (operate false 6 1806336 20 5 load1 load2 route3R5)
def route3R4 : Route := ⟨⟨7,2,0⟩,⟨9,2,0⟩,3612672,0,0,171500171,39715949,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R4 := held (operate false 6 1806336 20 4 load1 load2 route3R4)
def route3R3 : Route := ⟨⟨6,3,0⟩,⟨6,3,0⟩,3612672,0,0,21430799,4926045,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R3 := held (operate false 6 1806336 20 3 load1 load2 route3R3)
def route3R2 : Route := ⟨⟨6,3,0⟩,⟨6,3,0⟩,3612672,0,0,2476830,566445,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R2 := held (operate false 6 1806336 20 2 load1 load2 route3R2)
def route3R1 : Route := ⟨⟨3,6,0⟩,⟨3,6,0⟩,3612672,0,0,253437,56269,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R1 := held (operate false 6 1806336 20 1 load1 load2 route3R1)
def route3R0 : Route := ⟨⟨3,6,0⟩,⟨3,6,0⟩,3612672,0,0,16965,3101,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R0 := held (operate false 6 1806336 20 0 load1 load2 route3R0)
end Astra.P7
end
