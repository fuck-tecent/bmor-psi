import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells11P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms5P3
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells5P0

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to bound memory by a disjoint restricted convolution on prime residues. -/

namespace Astra.P5.Half3B0
def cfg9 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,3870537,1814711,20,32091636972,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored9 := held (Split.run 4 2842624 9 7 false load1 load2 cfg9)
def cfg8 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,5685248,0,0,7247256150,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored8 := held (Collapse.priceWord 4 8 (Astra.Split.sideAmount false 7 initialValues) book2 + 1)
def cfg7 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,5685248,0,0,1607023478,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored7 := held (Collapse.priceWord 4 7 (Astra.Split.sideAmount false 7 initialValues) book2 + 1)
end Astra.P5.Half3B0
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P5
def route3R6 : Route := ⟨⟨8,2,0⟩,⟨0,1,0⟩,5685248,0,0,342445194,97795767,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R6 := held (operate false 4 2842624 20 6 load1 load2 route3R6)
def route3R5 : Route := ⟨⟨7,2,0⟩,⟨8,2,0⟩,5685248,0,0,68585031,19540777,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R5 := held (operate false 4 2842624 20 5 load1 load2 route3R5)
def route3R4 : Route := ⟨⟨6,2,0⟩,⟨7,2,0⟩,5685248,0,0,13205339,3751208,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R4 := held (operate false 4 2842624 20 4 load1 load2 route3R4)
def route3R3 : Route := ⟨⟨6,2,0⟩,⟨6,2,0⟩,5685248,0,0,2421189,687007,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R3 := held (operate false 4 2842624 20 3 load1 load2 route3R3)
def route3R2 : Route := ⟨⟨4,4,0⟩,⟨4,4,0⟩,5685248,0,0,416191,117471,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R2 := held (operate false 4 2842624 20 2 load1 load2 route3R2)
def route3R1 : Route := ⟨⟨3,4,0⟩,⟨4,4,0⟩,5685248,0,0,61271,16449,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R1 := held (operate false 4 2842624 20 1 load1 load2 route3R1)
def route3R0 : Route := ⟨⟨3,4,0⟩,⟨3,4,0⟩,5685248,0,0,5600,1266,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R0 := held (operate false 4 2842624 20 0 load1 load2 route3R0)
end Astra.P5
end
