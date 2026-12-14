import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms3P6
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells3P0

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to bound memory by a disjoint restricted convolution on prime residues. -/

namespace Astra.P3.Half3B0
def cfg7 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,12488341,774507,20,14663456008,0,10⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored7 := held (Split.run 2 6631424 7 6 false load1 load2 cfg7)
def cfg6 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,13262848,0,0,2549141987,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored6 := held (Collapse.priceWord 2 6 (Astra.Split.sideAmount false 6 initialValues) book2 + 1)
end Astra.P3.Half3B0
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P3
def route3R5 : Route := ⟨⟨8,2,0⟩,⟨0,1,0⟩,13262848,0,0,422596589,106740596,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R5 := held (operate false 2 6631424 20 5 load1 load2 route3R5)
def route3R4 : Route := ⟨⟨7,2,0⟩,⟨8,2,0⟩,13262848,0,0,64577154,16241152,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R4 := held (operate false 2 6631424 20 4 load1 load2 route3R4)
def route3R3 : Route := ⟨⟨6,2,0⟩,⟨7,2,0⟩,13262848,0,0,9333864,2336435,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R3 := held (operate false 2 6631424 20 3 load1 load2 route3R3)
def route3R2 : Route := ⟨⟨6,2,0⟩,⟨5,2,2⟩,13262848,0,0,1255271,313422,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R2 := held (operate false 2 6631424 20 2 load1 load2 route3R2)
def route3R1 : Route := ⟨⟨3,3,2⟩,⟨3,3,2⟩,13262848,0,0,148428,35696,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R1 := held (operate false 2 6631424 20 1 load1 load2 route3R1)
def route3R0 : Route := ⟨⟨3,3,2⟩,⟨3,3,2⟩,13262848,0,0,11187,2233,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R0 := held (operate false 2 6631424 20 0 load1 load2 route3R0)
end Astra.P3
end
