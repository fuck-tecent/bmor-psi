import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells43P2
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells37P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms41P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells41P0

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to bound memory by a disjoint restricted convolution on prime residues. -/

namespace Astra.P41.Half3B0
def cfg8 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,182938,316774,20,120546475395,0,14⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored8 := held (Split.run 40 249856 8 7 false load1 load2 cfg8)
def cfg7 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,432794,66918,20,20648002311,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored7 := held (Split.run 40 249856 7 7 false load1 load2 cfg7)
end Astra.P41.Half3B0
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P41
def route3R5 : Route := ⟨⟨8,2,0⟩,⟨0,1,0⟩,499712,0,0,526575633,130374792,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R5 := held (operate false 40 249856 20 5 load1 load2 route3R5)
def route3R4 : Route := ⟨⟨7,2,0⟩,⟨8,2,0⟩,499712,0,0,78286216,19286386,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R4 := held (operate false 40 249856 20 4 load1 load2 route3R4)
def route3R3 : Route := ⟨⟨6,3,0⟩,⟨6,3,0⟩,499712,0,0,11005271,2694532,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R3 := held (operate false 40 249856 20 3 load1 load2 route3R3)
def route3R2 : Route := ⟨⟨6,3,0⟩,⟨6,3,0⟩,499712,0,0,1438482,350837,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R2 := held (operate false 40 249856 20 2 load1 load2 route3R2)
def route3R1 : Route := ⟨⟨3,6,0⟩,⟨3,6,0⟩,499712,0,0,165693,38958,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R1 := held (operate false 40 249856 20 1 load1 load2 route3R1)
def route3R0 : Route := ⟨⟨3,6,0⟩,⟨3,6,0⟩,499712,0,0,12206,2378,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R0 := held (operate false 40 249856 20 0 load1 load2 route3R0)
def route3R6 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,499712,0,0,3402913742,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R6 := held (Collapse.priceWord 40 6 (Astra.Split.sideAmount false 7 initialValues) book2 + 1)
end Astra.P41
end
