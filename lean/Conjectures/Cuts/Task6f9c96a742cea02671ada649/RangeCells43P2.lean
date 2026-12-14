import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms19P1
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeBasics
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeAtoms43P0
import Conjectures.Cuts.Task6f9c96a742cea02671ada649.RangeCells43P1

/- Apache License 2.0. Codex, 2026-12-12. Combined the following blocks for independent checking. -/

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to bound memory by a disjoint restricted convolution on prime residues. -/

namespace Astra.P43.Half3B0
def cfg10 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,301968,173168,20,32116730913,0,12⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored10 := held (Split.run 42 237568 10 8 false load1 load2 cfg10)
def cfg9 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,475136,0,0,8172287253,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored9 := held (Collapse.priceWord 42 9 (Astra.Split.sideAmount false 8 initialValues) book2 + 1)
def cfg8 : Route := ⟨⟨0,1,0⟩,⟨0,1,0⟩,475136,0,0,2041132067,0,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def stored8 := held (Collapse.priceWord 42 8 (Astra.Split.sideAmount false 8 initialValues) book2 + 1)
end Astra.P43.Half3B0
end

section
/- Apache License 2.0. Based on Astra.
Codex, 2026-12-12. Modified to verify exact cyclic convolution mass over complete overlapping diagonals. -/

namespace Astra.P43
def route3R7 : Route := ⟨⟨8,2,0⟩,⟨0,1,0⟩,475136,0,0,490389148,143312293,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R7 := held (operate false 42 237568 20 7 load1 load2 route3R7)
def route3R6 : Route := ⟨⟨7,2,0⟩,⟨8,2,0⟩,475136,0,0,112720815,32773402,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R6 := held (operate false 42 237568 20 6 load1 load2 route3R6)
def route3R5 : Route := ⟨⟨7,2,0⟩,⟨7,2,0⟩,475136,0,0,25127235,7257680,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R5 := held (operate false 42 237568 20 5 load1 load2 route3R5)
def route3R4 : Route := ⟨⟨6,3,0⟩,⟨6,3,0⟩,475136,0,0,5396563,1549150,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R4 := held (operate false 42 237568 20 4 load1 load2 route3R4)
def route3R3 : Route := ⟨⟨6,3,0⟩,⟨6,3,0⟩,475136,0,0,1108212,315590,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R3 := held (operate false 42 237568 20 3 load1 load2 route3R3)
def route3R2 : Route := ⟨⟨3,6,0⟩,⟨3,6,0⟩,475136,0,0,210470,58026,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R2 := held (operate false 42 237568 20 2 load1 load2 route3R2)
def route3R1 : Route := ⟨⟨3,6,0⟩,⟨3,6,0⟩,475136,0,0,32271,8012,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R1 := held (operate false 42 237568 20 1 load1 load2 route3R1)
def route3R0 : Route := ⟨⟨3,6,0⟩,⟨3,6,0⟩,475136,0,0,2772,445,0⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 55000 in
noncomputable def z3R0 := held (operate false 42 237568 20 0 load1 load2 route3R0)
end Astra.P43
end
